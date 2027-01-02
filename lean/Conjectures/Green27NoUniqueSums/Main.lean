import Conjectures.Green27NoUniqueSums.DetTest
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The lower bound, conditional on the coordinate construction of Sections 2–6

The written proof has two parts.  Section 1 proves the determinant test (formalized in
`determinant_test`).  Sections 2–6 then construct, by a long probabilistic argument, marks in
three lists `S, T, W` and integer forms for all labels meeting the budgets of Section 1:

* `|S| ≪ r log L` and `log (2 H_S) ≪ L ^ 6`,
* `|T| ≪ √U` and `log (2 H_T) ≪ L`,
* `|W| ≪ √n (log L) ^ 2` and `log (2 H_W) ≪ (log L) ^ 2`,

where `L = log n`, `r = √n / L ^ 6`, `U = n / L ^ 6`.  That construction is **not** formalized.
It is the single hypothesis `CoordinateConstruction` below, which states exactly the output of
Sections 2–6 (for large `n`, under the normalisations `0 ∈ A` and `log p ≥ √n` that the written
proof makes at the start of Section 1).  From it we derive, with complete proofs:

* `log_le_of_coordinateConstruction`: `log p ≤ K √n (log log n) ^ 4` for every inclusion-minimal
  admissible `A ⊆ ZMod p` with `n ≥ N₁` elements (the Theorem of the written proof);
* `m_lower_bound_of_coordinateConstruction`: `m p ≥ c (log p) ^ 2 / (log log log p) ^ 8` for all
  primes `p ≥ P₀` (the README claim).
-/

open Finset

namespace Green27NoUniqueSums

/-- `L = log n`. -/
noncomputable def budgetL (n : ℕ) : ℝ := Real.log n

/-- `r = √n / L ^ 6`. -/
noncomputable def budgetR (n : ℕ) : ℝ := Real.sqrt n / budgetL n ^ 6

/-- `U = n / L ^ 6`. -/
noncomputable def budgetU (n : ℕ) : ℝ := n / budgetL n ^ 6

/-- `G = √n L ^ 6`. -/
noncomputable def budgetG (n : ℕ) : ℝ := Real.sqrt n * budgetL n ^ 6

/-- The identities `U = √n r`, `G = n / r` and `U G = n ^ (3/2)` of Section 1 (for `n ≥ 2`). -/
theorem budget_identities {n : ℕ} (hn : 2 ≤ n) :
    budgetU n = Real.sqrt n * budgetR n ∧ budgetG n = n / budgetR n ∧
      budgetU n * budgetG n = Real.sqrt n ^ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < budgetL n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hL6 : budgetL n ^ 6 ≠ 0 := (pow_pos hL 6).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [budgetU, budgetR, mul_div_assoc', ← sq, hs]
  · rw [budgetG, budgetR, div_div_eq_mul_div, eq_div_iff hs0.ne']
    linear_combination (budgetL n ^ 6) * hs
  · have h : (n : ℝ) / budgetL n ^ 6 * (Real.sqrt n * budgetL n ^ 6) = n * Real.sqrt n := by
      field_simp
    rw [budgetU, budgetG, h]
    linear_combination (-(Real.sqrt n)) * hs

/-- The number of marks in list `V`. -/
def listCard {J : Type} [Fintype J] (lst : J → Fin 3) (V : Fin 3) : ℕ :=
  (univ.filter (fun j => lst j = V)).card

/-- **Hypothesis: the coordinate construction of Sections 2–6 of the written proof.**  There are
absolute constants `C > 0` and `N₀` such that for every prime `p` and every inclusion-minimal
admissible `A ⊆ ZMod p` with `0 ∈ A`, `n = |A| ≥ N₀` and `log p ≥ √n`, there are marks `J`
(copies of labels `lab j ∈ A`) in three lists `lst j ∈ {0, 1, 2}` (the lists `S, T, W`), integer
forms `f a` correct in `ZMod p` and heights `H V ≥ 1` bounding the coefficient mass of every form
in list `V`, within the budgets of Section 1 of the written proof.  This is a claim of the written
note itself, not a published theorem; it is not formalized here. -/
def CoordinateConstruction : Prop :=
  ∃ C N₀ : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    IsMinimalAdmissible A → (0 : ZMod p) ∈ A → N₀ ≤ A.card →
    Real.sqrt A.card ≤ Real.log p →
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (lab : J → ZMod p) (lst : J → Fin 3)
      (f : ZMod p → J → ℤ) (H : Fin 3 → ℝ),
      (∀ j, lab j ∈ A) ∧ (∀ a ∈ A, ∑ j, (f a j : ZMod p) * lab j = a) ∧ (∀ V, 1 ≤ H V) ∧
      (∀ a ∈ A, ∀ V, ∑ j ∈ univ.filter (fun j => lst j = V), |(f a j : ℝ)| ≤ H V) ∧
      (listCard lst 0 : ℝ) ≤ C * budgetR A.card * Real.log (budgetL A.card) ∧
      Real.log (2 * H 0) ≤ C * budgetL A.card ^ 6 ∧
      (listCard lst 1 : ℝ) ≤ C * Real.sqrt (budgetU A.card) ∧
      Real.log (2 * H 1) ≤ C * budgetL A.card ∧
      (listCard lst 2 : ℝ) ≤ C * Real.sqrt A.card * Real.log (budgetL A.card) ^ 2 ∧
      Real.log (2 * H 2) ≤ C * Real.log (budgetL A.card) ^ 2

theorem log_seven_mul_le {x : ℝ} (hx : 1 ≤ x) : Real.log (7 * x) ≤ 2 + Real.log (2 * x) := by
  have h1 : Real.log (7 * x) ≤ Real.log (8 * x) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log (8 * x) = 2 * Real.log 2 + Real.log (2 * x) := by
    rw [show (8 : ℝ) * x = 2 ^ 2 * (2 * x) by ring, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    norm_num
  have h3 := Real.log_two_lt_d9
  norm_num at h3
  linarith

/-- **Theorem (conditional on `CoordinateConstruction`).**  There are absolute constants `K > 0`
and `N₁` such that every inclusion-minimal admissible `A ⊆ ZMod p` with `n = |A| ≥ N₁` satisfies
`log p ≤ K √n (log log n) ^ 4`. -/
theorem log_le_of_coordinateConstruction (hC : CoordinateConstruction) :
    ∃ K N₁ : ℝ, 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
      IsMinimalAdmissible A → N₁ ≤ A.card →
      Real.log p ≤ K * Real.sqrt A.card * Real.log (Real.log A.card) ^ 4 := by
  obtain ⟨C, N₀, hC0, hcons⟩ := hC
  refine ⟨max 1 (3 * C * (2 + C)), max N₀ (Real.exp (Real.exp 1)), by positivity, ?_⟩
  intro p _ A hA hN
  set n := A.card with hn
  set K := max 1 (3 * C * (2 + C))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKC : 3 * C * (2 + C) ≤ K := le_max_right _ _
  have hnE : Real.exp (Real.exp 1) ≤ n := le_trans (le_max_right _ _) hN
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hnE
  have hLe : Real.exp 1 ≤ budgetL n := (Real.le_log_iff_exp_le hn0).2 hnE
  have hL0 : 0 < budgetL n := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hl1 : 1 ≤ Real.log (budgetL n) := (Real.le_log_iff_exp_le hL0).2 hLe
  have hL1 : 1 ≤ budgetL n := le_trans (by linarith [Real.add_one_le_exp 1]) hLe
  show Real.log p ≤ K * Real.sqrt n * Real.log (budgetL n) ^ 4
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hℓ4 : 1 ≤ Real.log (budgetL n) ^ 4 := one_le_pow₀ hl1
  by_cases hsmall : Real.log p < Real.sqrt n
  · calc Real.log p ≤ Real.sqrt n := hsmall.le
      _ = 1 * Real.sqrt n * 1 := by ring
      _ ≤ K * Real.sqrt n * Real.log (budgetL n) ^ 4 := by gcongr
  push Not at hsmall
  obtain ⟨A', hA', h0, hc⟩ := hA.exists_translate_zero
  obtain ⟨J, _, _, lab, lst, f, H, hlab, hf, hH1, hH, hS, hHS, hT, hHT, hW, hHW⟩ :=
    hcons p A' hA' h0 (by rw [hc]; exact le_trans (le_max_left _ _) hN) (by rw [hc]; exact hsmall)
  rw [hc, ← hn] at hS hHS hT hHT hW hHW
  have htest := determinant_test hA' h0 lab hlab lst f hf H hH1 hH
  rw [Fin.sum_univ_three] at htest
  change Real.log p ≤ (listCard lst 0 : ℝ) * _ + (listCard lst 1 : ℝ) * _ +
    (listCard lst 2 : ℝ) * _ at htest
  simp only [budgetR, budgetU] at hS hT
  set L := budgetL n with hL
  set ℓ := Real.log L with hℓ
  have hsU : Real.sqrt (n / L ^ 6) = Real.sqrt n / L ^ 3 := by
    rw [Real.sqrt_div' _ (by positivity), show L ^ 6 = (L ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsU] at hT
  have e0 := log_seven_mul_le (hH1 0)
  have e1 := log_seven_mul_le (hH1 1)
  have e2 := log_seven_mul_le (hH1 2)
  have c0 : (0 : ℝ) ≤ listCard lst 0 := Nat.cast_nonneg _
  have c1 : (0 : ℝ) ≤ listCard lst 1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ listCard lst 2 := Nat.cast_nonneg _
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ hL1
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  -- list S
  have tS : (listCard lst 0 : ℝ) * Real.log (7 * H 0) ≤ C * (2 + C) * Real.sqrt n * ℓ ^ 4 := by
    calc (listCard lst 0 : ℝ) * Real.log (7 * H 0)
        ≤ (C * (Real.sqrt n / L ^ 6) * ℓ) * (2 + C * L ^ 6) := by
          apply mul_le_mul hS (by linarith) (Real.log_nonneg (by linarith [hH1 0])) (by positivity)
      _ = C * Real.sqrt n * ℓ * (2 / L ^ 6 + C) := by field_simp
      _ ≤ C * Real.sqrt n * ℓ * (2 + C) := by
          gcongr
          exact div_le_self (by norm_num) hL6
      _ ≤ C * Real.sqrt n * ℓ ^ 4 * (2 + C) := by
          gcongr
          calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
            _ ≤ ℓ ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
      _ = C * (2 + C) * Real.sqrt n * ℓ ^ 4 := by ring
  -- list T
  have tT : (listCard lst 1 : ℝ) * Real.log (7 * H 1) ≤ C * (2 + C) * Real.sqrt n * ℓ ^ 4 := by
    calc (listCard lst 1 : ℝ) * Real.log (7 * H 1)
        ≤ (C * (Real.sqrt n / L ^ 3)) * (2 + C * L) := by
          apply mul_le_mul hT (by linarith) (Real.log_nonneg (by linarith [hH1 1])) (by positivity)
      _ = C * Real.sqrt n * (2 / L ^ 3 + C / L ^ 2) := by field_simp
      _ ≤ C * Real.sqrt n * (2 + C) := by
          gcongr
          · exact div_le_self (by norm_num) hL3
          · exact div_le_self hC0.le (one_le_pow₀ hL1)
      _ ≤ C * Real.sqrt n * (2 + C) * ℓ ^ 4 := le_mul_of_one_le_right (by positivity) hℓ4
      _ = C * (2 + C) * Real.sqrt n * ℓ ^ 4 := by ring
  -- list W
  have tW : (listCard lst 2 : ℝ) * Real.log (7 * H 2) ≤ C * (2 + C) * Real.sqrt n * ℓ ^ 4 := by
    have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hl1
    calc (listCard lst 2 : ℝ) * Real.log (7 * H 2)
        ≤ (C * Real.sqrt n * ℓ ^ 2) * (2 + C * ℓ ^ 2) := by
          apply mul_le_mul hW (by linarith) (Real.log_nonneg (by linarith [hH1 2])) (by positivity)
      _ ≤ (C * Real.sqrt n * ℓ ^ 2) * (2 * ℓ ^ 2 + C * ℓ ^ 2) := by
          gcongr; linarith
      _ = C * (2 + C) * Real.sqrt n * ℓ ^ 4 := by ring
  calc Real.log p ≤ _ := htest
    _ ≤ 3 * (C * (2 + C) * Real.sqrt n * ℓ ^ 4) := by linarith
    _ = (3 * C * (2 + C)) * Real.sqrt n * ℓ ^ 4 := by ring
    _ ≤ K * Real.sqrt n * ℓ ^ 4 := by gcongr

/-- Unconditional consequence of Section 1: for an odd prime `p`, `p ≤ 4 ^ m p`, so
`m p ≥ log p / log 4`. -/
theorem prime_le_four_pow_m {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) : p ≤ 4 ^ m p := by
  obtain ⟨A, hA, -, hc⟩ := exists_minimal_card_eq_m h2
  calc p ≤ 4 ^ (A.card - 1) := prime_le_four_pow hA
    _ ≤ 4 ^ A.card := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    _ = 4 ^ m p := by rw [hc]

/-- **Main bound (conditional on `CoordinateConstruction`).**  There are an absolute constant
`c > 0` and a threshold `P₀` such that every prime `p ≥ P₀` satisfies
`m p ≥ c (log p) ^ 2 / (log log log p) ^ 8`. -/
theorem m_lower_bound_of_coordinateConstruction (hC : CoordinateConstruction) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      c * Real.log p ^ 2 / Real.log (Real.log (Real.log p)) ^ 8 ≤ m p := by
  obtain ⟨K, N₁, hK, hbound⟩ := log_le_of_coordinateConstruction hC
  set c : ℝ := min 1 (1 / (256 * K ^ 2)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  refine ⟨c, hc0, ⌈max (Real.exp (Real.exp (Real.exp 1))) (Real.exp (N₁ * Real.log 4))⌉₊ + 3,
    ?_⟩
  intro p _ hP
  have hp3 : 3 ≤ p := le_trans (Nat.le_add_left 3 _) hP
  have hP' : max (Real.exp (Real.exp (Real.exp 1))) (Real.exp (N₁ * Real.log 4)) ≤ p := by
    have h1 := Nat.le_ceil (max (Real.exp (Real.exp (Real.exp 1))) (Real.exp (N₁ * Real.log 4)))
    have h2 : ((⌈max (Real.exp (Real.exp (Real.exp 1))) (Real.exp (N₁ * Real.log 4))⌉₊ : ℕ) : ℝ)
        ≤ p := by exact_mod_cast le_trans (Nat.le_add_right _ 3) hP
    linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨A, hA, -, hcard⟩ := exists_minimal_card_eq_m (p := p) (by omega)
  set n := m p with hn
  -- `log p` is large
  have hlogp : Real.exp (Real.exp 1) ≤ Real.log p :=
    (Real.le_log_iff_exp_le hp0).2 (le_trans (le_max_left _ _) hP')
  have hlp0 : 0 < Real.log p := lt_of_lt_of_le (Real.exp_pos _) hlogp
  have hllp : Real.exp 1 ≤ Real.log (Real.log p) := (Real.le_log_iff_exp_le hlp0).2 hlogp
  have hllp0 : 0 < Real.log (Real.log p) := lt_of_lt_of_le (Real.exp_pos _) hllp
  have hlll : 1 ≤ Real.log (Real.log (Real.log p)) := (Real.le_log_iff_exp_le hllp0).2 hllp
  set t := Real.log (Real.log (Real.log p)) with ht
  have ht8 : 1 ≤ t ^ 8 := one_le_pow₀ hlll
  -- `n` is large, from `p ≤ 4 ^ n`
  have h4 : (p : ℝ) ≤ 4 ^ n := by exact_mod_cast prime_le_four_pow_m (p := p) (by omega)
  have hlog4 : Real.log p ≤ n * Real.log 4 := by
    have := Real.log_le_log hp0 h4
    rwa [Real.log_pow] at this
  have hN : N₁ * Real.log 4 ≤ Real.log p :=
    (Real.le_log_iff_exp_le hp0).2 (le_trans (le_max_right _ _) hP')
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hnN : N₁ ≤ n := by
    have := le_trans hN hlog4
    exact le_of_mul_le_mul_right this hl4
  have hmain := hbound p A hA (by rw [hcard]; exact hnN)
  rw [hcard] at hmain
  have hlhs_le : c * Real.log p ^ 2 / t ^ 8 ≤ Real.log p ^ 2 / (256 * K ^ 2 * t ^ 8) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : c ≤ 1 / (256 * K ^ 2) := min_le_right _ _
    have h' : c * (256 * K ^ 2) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at this
    calc c * Real.log p ^ 2 * (256 * K ^ 2 * t ^ 8)
        = (c * (256 * K ^ 2)) * (Real.log p ^ 2 * t ^ 8) := by ring
      _ ≤ 1 * (Real.log p ^ 2 * t ^ 8) := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = Real.log p ^ 2 * t ^ 8 := by ring
  -- numerical facts
  have h5 : Real.log 4 < 1.4 := by
    have := Real.log_two_lt_d9
    norm_num at this
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have he1 : Real.exp 1 + 1 ≤ Real.log p :=
    le_trans (Real.add_one_le_exp (Real.exp 1)) hlogp
  have he2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  by_cases hbig : Real.log p ^ 2 ≤ (n : ℝ)
  · calc c * Real.log p ^ 2 / t ^ 8 ≤ Real.log p ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have : c ≤ 1 := min_le_left _ _
          calc c * Real.log p ^ 2 ≤ 1 * Real.log p ^ 2 :=
                mul_le_mul_of_nonneg_right this (sq_nonneg _)
            _ ≤ Real.log p ^ 2 * t ^ 8 := by nlinarith [sq_nonneg (Real.log p)]
      _ ≤ (n : ℝ) := hbig
  push Not at hbig
  -- small case: `n ≥ 3`, `log log n ≥ 0` and `log log n ≤ 2 log log log p`
  have hn3 : (3 : ℝ) ≤ n := by
    by_contra hlt
    push Not at hlt
    have hle : n ≤ 2 := by
      have : (n : ℝ) < 3 := hlt
      exact_mod_cast (show n < 3 by exact_mod_cast this) |> Nat.lt_succ_iff.1
    have : (n : ℝ) ≤ 2 := by exact_mod_cast hle
    nlinarith [mul_le_mul_of_nonneg_right this hl4.le]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : Real.log n < 2 * Real.log (Real.log p) := by
    have := Real.log_lt_log hn0 hbig
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogn1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_d9]
  have hlogn0 : 0 < Real.log n := by linarith
  have hll0 : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlogn1
  have hll : Real.log (Real.log n) ≤ 2 * t := by
    have h1 : Real.log (Real.log n) ≤ Real.log (2 * Real.log (Real.log p)) :=
      Real.log_le_log hlogn0 hlogn.le
    rw [Real.log_mul (by norm_num) hllp0.ne'] at h1
    have h2 := Real.log_two_lt_d9
    norm_num at h2
    linarith
  have hsq : Real.log p ^ 2 ≤ 256 * K ^ 2 * n * t ^ 8 := by
    have h1 : Real.log p ≤ K * Real.sqrt n * (2 * t) ^ 4 := by
      calc Real.log p ≤ K * Real.sqrt n * Real.log (Real.log n) ^ 4 := hmain
        _ ≤ K * Real.sqrt n * (2 * t) ^ 4 := by gcongr
    have h2 := pow_le_pow_left₀ hlp0.le h1 2
    calc Real.log p ^ 2 ≤ (K * Real.sqrt n * (2 * t) ^ 4) ^ 2 := h2
      _ = 256 * K ^ 2 * Real.sqrt n ^ 2 * t ^ 8 := by ring
      _ = 256 * K ^ 2 * n * t ^ 8 := by rw [Real.sq_sqrt hn0.le]
  calc c * Real.log p ^ 2 / t ^ 8 ≤ Real.log p ^ 2 / (256 * K ^ 2 * t ^ 8) := hlhs_le
    _ ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith

end Green27NoUniqueSums
