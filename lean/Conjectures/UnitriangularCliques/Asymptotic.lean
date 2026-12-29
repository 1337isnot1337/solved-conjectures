import Conjectures.UnitriangularCliques.Group
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The exact main term and the first two orders

The number `ω_n(q)` differs from the exact maximum on the two largest indices by at most
`C q^(M-2)`, and this gives its first two terms and the term with the deficiency
`δ(q) = q² + 1 - μ(q)`.
-/

namespace UnitriangularCliques

open Finset Matrix

universe u

/-- `M = C(n-1, 2)`. -/
def expo (n : ℕ) : ℕ := (n - 1).choose 2

/-- `A + B + D (μ - 1)` with `A = (q-1)^(n-2) q^(M-n+2)`, `B = 2 (q-1)^(n-3) q^(M-n+2)` and
`D = ((n-3) q + 1) (q-1)^(n-3) q^(M-n-1)`. -/
def mainTerm (n q μ : ℕ) : ℕ :=
  (q - 1) ^ (n - 2) * q ^ (expo n + 2 - n) + 2 * (q - 1) ^ (n - 3) * q ^ (expo n + 2 - n) +
    ((n - 3) * q + 1) * (q - 1) ^ (n - 3) * q ^ (expo n - (n + 1)) * (μ - 1)

theorem expo_add (m : ℕ) : expo (m + 3) = (m + 1).choose 2 + (m + 1) := by
  rw [expo, show m + 3 - 1 = m + 1 + 1 by omega, Nat.choose_succ_succ' (m + 1) 1,
    Nat.choose_one_right, add_comm]

theorem three_le_choose {m : ℕ} (hm : 2 ≤ m) : 3 ≤ (m + 1).choose 2 :=
  calc 3 = (2 + 1).choose 2 := rfl
    _ ≤ _ := Nat.choose_le_choose 2 (by omega)

/-- **The two largest indices.** For `n ≥ 5` the largest number of pairwise noncommuting elements
`g` of `U_n(q)` for which `g - 1` has nilpotency index `n` or `n - 1` is exactly
`A + B + D (μ(q) - 1)`. -/
theorem ncMax_topSet_eq {n : ℕ} (hn : 5 ≤ n) (F : Type*) [Field F] [Fintype F] :
    ncMax (topSet n F) = mainTerm n (Fintype.card F) (ovoidNumber F) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  have hm : 2 ≤ m := by omega
  have h3 := three_le_choose hm
  rw [ncMax_topSet (by omega), show m + 3 - 2 = m + 1 by omega, ncMax_top hm, mainTerm,
    ovoidNumber_eq, expo_add, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega,
    show (m + 1).choose 2 + (m + 1) + 2 - (m + 3) = (m + 1).choose 2 by omega,
    show (m + 1).choose 2 + (m + 1) - (m + 3 + 1) = (m + 1).choose 2 - 3 by omega,
    Nat.add_sub_cancel]

/-- **The main estimate.** For `n ≥ 5` there is a constant `C`, depending only on `n`, with
`0 ≤ ω_n(q) - (A + B + D (μ(q) - 1)) ≤ C q^(M-2)` for every finite field. -/
theorem omega_bounds {n : ℕ} (hn : 5 ≤ n) : ∃ C : ℕ, ∀ (F : Type u) [Field F] [Fintype F],
    mainTerm n (Fintype.card F) (ovoidNumber F) ≤ omega n F ∧
      omega n F ≤ mainTerm n (Fintype.card F) (ovoidNumber F) +
        C * Fintype.card F ^ (expo n - 2) := by
  refine ⟨smallConst (n - 1), fun F _ _ => ?_⟩
  rw [← ncMax_topSet_eq hn F]
  refine ⟨ncMax_mono (Set.subset_univ _), ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have h1 := ncMax_small_le F (k := k) (by omega)
  have h2 : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  rw [h2, show k.choose 2 + k - (k + 2) = expo (k + 1) - 2 by
    rw [expo, Nat.add_sub_cancel]; omega] at h1
  rw [omega_eq, ncMax_topSet (by omega), show k + 1 - 2 = k - 1 by omega, Nat.add_sub_cancel]
  refine le_trans (le_trans (ncMax_mono ?_) (ncMax_union_le _ _)) (Nat.add_le_add_left h1 _)
  intro X hX
  by_cases h : X ^ (k - 1) = 0
  · exact Or.inr ⟨hX, h⟩
  · exact Or.inl ⟨hX, h⟩

/-! ### Expansion -/

/-- The deficiency `δ(q) = q² + 1 - μ(q)`. -/
noncomputable def deficiency (F : Type*) [Field F] [Fintype F] : ℝ :=
  (Fintype.card F : ℝ) ^ 2 + 1 - ovoidNumber F

theorem deficiency_eq (F : Type*) [Field F] [Fintype F] :
    deficiency F = (Fintype.card F : ℝ) ^ 2 - chartNumber F := by
  rw [deficiency, ovoidNumber_eq]; push_cast; ring

theorem deficiency_nonneg (F : Type*) [Field F] [Fintype F] : 0 ≤ deficiency F := by
  rw [deficiency_eq, sub_nonneg]
  exact_mod_cast chartNumber_le (F := F)

theorem deficiency_le (F : Type*) [Field F] [Fintype F] :
    deficiency F ≤ (Fintype.card F : ℝ) ^ 2 := by
  rw [deficiency_eq, sub_le_self_iff]
  exact Nat.cast_nonneg _

/-- The deficiency vanishes in characteristic two. -/
theorem deficiency_of_char_two (F : Type*) [Field F] [Fintype F] [CharP F 2] :
    deficiency F = 0 := by
  rw [deficiency_eq, chartNumber_of_char_two]; push_cast; ring

theorem sub_one_pow_bounds (m : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, 1 ≤ x →
    |x ^ 2 * (x - 1) ^ m - x ^ (m + 2) + m * x ^ (m + 1)| ≤ c * x ^ m := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun x _ => by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨2 * c + m, by positivity, fun x hx => ?_⟩
    have h1 := h x hx
    have hx0 : 0 ≤ x := by linarith
    have hp : 0 ≤ x ^ m := pow_nonneg hx0 m
    have e : x ^ 2 * (x - 1) ^ (m + 1) - x ^ (m + 1 + 2) + ((m + 1 : ℕ) : ℝ) * x ^ (m + 1 + 1) =
        (x - 1) * (x ^ 2 * (x - 1) ^ m - x ^ (m + 2) + m * x ^ (m + 1)) + m * x ^ (m + 1) := by
      push_cast; ring
    rw [e]
    calc _ ≤ |(x - 1) * (x ^ 2 * (x - 1) ^ m - x ^ (m + 2) + m * x ^ (m + 1))| +
          |m * x ^ (m + 1)| := abs_add_le _ _
      _ ≤ x * (c * x ^ m) + m * x ^ (m + 1) := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x - 1),
            abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * x ^ (m + 1))]
          have := mul_le_mul (by linarith : x - 1 ≤ x) h1 (abs_nonneg _) hx0
          linarith
      _ ≤ _ := by
          have : 0 ≤ c * x ^ (m + 1) := by positivity
          have e2 : x * (c * x ^ m) = c * x ^ (m + 1) := by ring
          rw [e2]; linarith

theorem sub_one_pow_bounds' (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    |x * (x - 1) ^ m - x ^ (m + 1)| ≤ m * x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx0 : 0 ≤ x := by linarith
    have e : x * (x - 1) ^ (m + 1) - x ^ (m + 1 + 1) =
        (x - 1) * (x * (x - 1) ^ m - x ^ (m + 1)) - x ^ (m + 1) := by ring
    rw [e]
    calc _ ≤ |(x - 1) * (x * (x - 1) ^ m - x ^ (m + 1))| + |x ^ (m + 1)| := abs_sub _ _
      _ ≤ x * (m * x ^ m) + x ^ (m + 1) := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x - 1),
            abs_of_nonneg (by positivity : 0 ≤ x ^ (m + 1))]
          have := mul_le_mul (by linarith : x - 1 ≤ x) ih (abs_nonneg _) hx0
          linarith
      _ = _ := by push_cast; ring

/-- The expansion of the main term. -/
theorem mainTerm_expansion {n : ℕ} (hn : 5 ≤ n) : ∃ C : ℝ, ∀ (F : Type u) [Field F] [Fintype F],
    |(mainTerm n (Fintype.card F) (ovoidNumber F) : ℝ) -
      ((Fintype.card F : ℝ) ^ expo n + (Fintype.card F : ℝ) ^ (expo n - 1) -
        ((n : ℝ) - 3) * (Fintype.card F : ℝ) ^ (expo n - 3) * deficiency F)| ≤
      C * (Fintype.card F : ℝ) ^ (expo n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  have hm : 2 ≤ m := by omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' (three_le_choose hm)
  obtain ⟨c, hc, hE1⟩ := sub_one_pow_bounds m
  refine ⟨c + (1 + m) * m + 1 + (m * m + 1), fun F _ _ => ?_⟩
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hd0 := deficiency_nonneg F
  have hd1 := deficiency_le F
  have hμ : ((ovoidNumber F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ 2 - deficiency F := by
    rw [ovoidNumber_eq, Nat.add_sub_cancel, deficiency_eq]; ring
  rw [mainTerm, expo_add, hs]
  rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega,
    show s + 3 + (m + 1) + 2 - (m + 3) = s + 3 by omega,
    show s + 3 + (m + 1) - (m + 3 + 1) = s by omega,
    show s + 3 + (m + 1) - 1 = s + (m + 3) by omega,
    show s + 3 + (m + 1) - 3 = s + (m + 1) by omega,
    show s + 3 + (m + 1) - 2 = s + (m + 2) by omega,
    show s + 3 + (m + 1) = s + (m + 4) by omega]
  push_cast [hμ, Nat.cast_sub hq.le]
  set x : ℝ := (Fintype.card F : ℝ)
  set δ := deficiency F
  have hx : 1 ≤ x := by simpa [x] using (Nat.one_le_cast (α := ℝ)).2 hq.le
  have hx0 : 0 < x := by linarith
  have h1 := hE1 x hx
  have h2 := sub_one_pow_bounds' m x hx
  have h3 : |(x - 1) ^ m| ≤ x ^ m := by
    rw [abs_of_nonneg (pow_nonneg (by linarith) m)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) m
  set E1 := x ^ 2 * (x - 1) ^ m - x ^ (m + 2) + m * x ^ (m + 1) with hE1d
  set E2 := x * (x - 1) ^ m - x ^ (m + 1) with hE2d
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e : (x - 1) ^ (m + 1) * x ^ (s + 3) + 2 * (x - 1) ^ m * x ^ (s + 3) +
      (m * x + 1) * (x - 1) ^ m * x ^ s * (x ^ 2 - δ) -
      (x ^ (s + (m + 4)) + x ^ (s + (m + 3)) - (m + 3 - 3) * x ^ (s + (m + 1)) * δ) =
      x ^ s * (x ^ 2 * (E1 + (1 + m) * E2 + (x - 1) ^ m) - δ * (m * E2 + (x - 1) ^ m)) := by
    rw [hE1d, hE2d]; ring
  rw [e, abs_mul, abs_of_nonneg (pow_nonneg hx0.le s)]
  have h4 : |E1 + (1 + m) * E2 + (x - 1) ^ m| ≤ (c + (1 + m) * m + 1) * x ^ m := by
    calc _ ≤ |E1| + |(1 + m) * E2| + |(x - 1) ^ m| := abs_add_three _ _ _
      _ ≤ c * x ^ m + (1 + m) * (m * x ^ m) + x ^ m := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + m)]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 + m)
        linarith
      _ = _ := by ring
  have h5 : |m * E2 + (x - 1) ^ m| ≤ (m * m + 1) * x ^ m := by
    calc _ ≤ |m * E2| + |(x - 1) ^ m| := abs_add_le _ _
      _ ≤ m * (m * x ^ m) + x ^ m := by
        rw [abs_mul, abs_of_nonneg hm0]
        have := mul_le_mul_of_nonneg_left h2 hm0
        linarith
      _ = _ := by ring
  have h6 : |x ^ 2 * (E1 + (1 + m) * E2 + (x - 1) ^ m) - δ * (m * E2 + (x - 1) ^ m)| ≤
      (c + (1 + m) * m + 1 + (m * m + 1)) * x ^ (m + 2) := by
    calc _ ≤ |x ^ 2 * (E1 + (1 + m) * E2 + (x - 1) ^ m)| + |δ * (m * E2 + (x - 1) ^ m)| :=
          abs_sub _ _
      _ ≤ x ^ 2 * ((c + (1 + m) * m + 1) * x ^ m) + x ^ 2 * ((m * m + 1) * x ^ m) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_nonneg (sq_nonneg x)]
        exact add_le_add (mul_le_mul_of_nonneg_left h4 (sq_nonneg x))
          (mul_le_mul hd1 h5 (abs_nonneg _) (sq_nonneg x))
      _ = _ := by ring
  calc _ ≤ x ^ s * ((c + (1 + m) * m + 1 + (m * m + 1)) * x ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left h6 (pow_nonneg hx0.le s)
    _ = _ := by ring

/-- **The expansion.** For `n ≥ 5`,
`ω_n(q) = q^M + q^(M-1) - (n-3) q^(M-3) δ(q) + O_n(q^(M-2))`. -/
theorem omega_expansion {n : ℕ} (hn : 5 ≤ n) : ∃ C : ℝ, ∀ (F : Type u) [Field F] [Fintype F],
    |(omega n F : ℝ) - ((Fintype.card F : ℝ) ^ expo n + (Fintype.card F : ℝ) ^ (expo n - 1) -
        ((n : ℝ) - 3) * (Fintype.card F : ℝ) ^ (expo n - 3) * deficiency F)| ≤
      C * (Fintype.card F : ℝ) ^ (expo n - 2) := by
  obtain ⟨C₁, h₁⟩ := omega_bounds.{u} hn
  obtain ⟨C₂, h₂⟩ := mainTerm_expansion.{u} hn
  refine ⟨C₁ + C₂, fun F _ _ => ?_⟩
  obtain ⟨h3, h4⟩ := h₁ F
  have h3' : (mainTerm n (Fintype.card F) (ovoidNumber F) : ℝ) ≤ omega n F := by exact_mod_cast h3
  have h4' : (omega n F : ℝ) ≤ mainTerm n (Fintype.card F) (ovoidNumber F) +
      C₁ * (Fintype.card F : ℝ) ^ (expo n - 2) := by exact_mod_cast h4
  have h5 := abs_le.1 (h₂ F)
  have h6 : 0 ≤ (C₁ : ℝ) * (Fintype.card F : ℝ) ^ (expo n - 2) := by positivity
  rw [abs_le]
  constructor
  · nlinarith [h5.1]
  · nlinarith [h5.2]

theorem six_le_expo {n : ℕ} (hn : 5 ≤ n) : 6 ≤ expo n :=
  calc 6 = (4 : ℕ).choose 2 := rfl
    _ ≤ _ := Nat.choose_le_choose 2 (by omega)

/-- **Even orders.** In characteristic two, `ω_n(q) = q^M + q^(M-1) + O_n(q^(M-2))`. -/
theorem omega_char_two {n : ℕ} (hn : 5 ≤ n) :
    ∃ C : ℝ, ∀ (F : Type u) [Field F] [Fintype F] [CharP F 2],
      |(omega n F : ℝ) - ((Fintype.card F : ℝ) ^ expo n + (Fintype.card F : ℝ) ^ (expo n - 1))| ≤
        C * (Fintype.card F : ℝ) ^ (expo n - 2) := by
  obtain ⟨C, h⟩ := omega_expansion.{u} hn
  refine ⟨C, fun F _ _ _ => ?_⟩
  have := h F
  rwa [deficiency_of_char_two, mul_zero, sub_zero] at this

/-- **The leading term.** For every `n ≥ 5`, `ω_n(q) / q^M` tends to `1` as `q` runs through all
prime powers. -/
theorem omega_leading {n : ℕ} (hn : 5 ≤ n) : ∀ ε > 0, ∃ Q : ℕ, ∀ (F : Type u) [Field F]
    [Fintype F], Q ≤ Fintype.card F →
      |(omega n F : ℝ) / (Fintype.card F : ℝ) ^ expo n - 1| < ε := by
  intro ε hε
  obtain ⟨C, h⟩ := omega_expansion.{u} hn
  obtain ⟨Q, hQ⟩ := exists_nat_gt ((|C| + 1 + n) / ε)
  refine ⟨Q, fun F _ _ hF => ?_⟩
  have h6 := six_le_expo hn
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ expo n by omega)
  have h1 := h F
  have hd0 := deficiency_nonneg F
  have hd1 := deficiency_le F
  rw [hs, show s + 3 - 1 = s + 2 by omega, show s + 3 - 2 = s + 1 by omega,
    show s + 3 - 3 = s by omega] at h1
  rw [hs]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hQx : (Q : ℝ) ≤ Fintype.card F := by exact_mod_cast hF
  set x : ℝ := (Fintype.card F : ℝ)
  set δ := deficiency F
  have hx : 1 ≤ x := by simpa [x] using (Nat.one_le_cast (α := ℝ)).2 hq.le
  have hx0 : 0 < x := by linarith
  have hn3 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < x ^ (s + 3) := by positivity
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have h2 : (|C| + 1 + n) < ε * x := by
    rw [div_lt_iff₀ hε] at hQ
    nlinarith
  have h3 : |(omega n F : ℝ) - x ^ (s + 3)| ≤ (|C| + 1 + n) * x ^ (s + 2) := by
    have e : (omega n F : ℝ) - x ^ (s + 3) = ((omega n F : ℝ) -
        (x ^ (s + 3) + x ^ (s + 2) - ((n : ℝ) - 3) * x ^ s * δ)) +
        (x ^ (s + 2) - ((n : ℝ) - 3) * x ^ s * δ) := by ring
    have h4 : |x ^ (s + 2) - ((n : ℝ) - 3) * x ^ s * δ| ≤ (1 + n) * x ^ (s + 2) := by
      have h5 : ((n : ℝ) - 3) * x ^ s * δ ≤ n * x ^ (s + 2) := by
        calc _ ≤ (n * x ^ s) * x ^ 2 := by
              refine mul_le_mul ?_ hd1 hd0 (by positivity)
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      have h7 : 0 ≤ ((n : ℝ) - 3) * x ^ s * δ :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) hd0
      have h8 : 0 < x ^ (s + 2) := by positivity
      rw [abs_le]
      constructor <;> nlinarith
    have h5 : C * x ^ (s + 1) ≤ |C| * x ^ (s + 2) :=
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ hx (by omega)) (by positivity) (abs_nonneg C)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  calc _ ≤ _ := h3
    _ < ε * x * x ^ (s + 2) := mul_lt_mul_of_pos_right h2 (by positivity)
    _ = _ := by ring

end UnitriangularCliques
