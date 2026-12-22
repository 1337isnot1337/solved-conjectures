import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# Counting lemmas for slowly growing additive bases

The target and endpoint assertions are defined here. The reduction to finite
stages, a carry rule, two-parabola counts, and a moment decomposition are
proved separately. The construction of the stages remains open in Lean.
-/

namespace RuzsaSlowBases

open Finset

section Statement

/-- Number of ordered pairs `(a, b)` of positive integers in `A` with `a + b = n`
(including the diagonal `a = b`). -/
noncomputable def repCount (A : Set ℕ) (n : ℕ) : ℕ :=
  by
    classical
    exact ((Finset.Ico 1 n).filter fun a => a ∈ A ∧ n - a ∈ A).card

/-- Target theorem of `results/ruzsa-slow-bases/README.md` (Ruzsa 1989, Problem 2.8). -/
def RuzsaSlowBasesStatement : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∃ (A : Set ℕ) (c C : ℝ), (∀ a ∈ A, 0 < a) ∧ 0 < c ∧ 0 < C ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (Real.log n / (Real.log (Real.log n)) ^ α) ≤ (repCount A n : ℝ) ∧
        (repCount A n : ℝ) ≤ C * (Real.log n / (Real.log (Real.log n)) ^ α)

/-- The endpoint case `α = 1` (`results/ruzsa-slow-bases/endpoint/solution.md`). -/
def RuzsaEndpointStatement : Prop :=
  ∃ (A : Set ℕ) (c C : ℝ), (∀ a ∈ A, 0 < a) ∧ 0 < c ∧ 0 < C ∧
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (Real.log n / Real.log (Real.log n)) ≤ (repCount A n : ℝ) ∧
      (repCount A n : ℝ) ≤ C * (Real.log n / Real.log (Real.log n))

lemma endpoint_of_general (h : RuzsaSlowBasesStatement) : RuzsaEndpointStatement := by
  obtain ⟨A, c, C, hpos, hc, hC, N₀, hN⟩ := h 1 zero_lt_one le_rfl
  refine ⟨A, c, C, hpos, hc, hC, N₀, fun n hn => ?_⟩
  simpa using hN n hn

end Statement

section StageUnion

/-- Ordered representations of `n` as `a + b` with `a ∈ S` and `b ∈ T` (`a, b ≥ 1`). -/
noncomputable def repCountBetween (S T : Set ℕ) (n : ℕ) : ℕ :=
  by
    classical
    exact ((Finset.Ico 1 n).filter fun a => a ∈ S ∧ n - a ∈ T).card

lemma repCount_eq_between (A : Set ℕ) (n : ℕ) :
    repCount A n = repCountBetween A A n := rfl

lemma repCount_mono {S T : Set ℕ} (hST : S ⊆ T) (n : ℕ) :
    repCount S n ≤ repCount T n := by
  classical
  unfold repCount
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha, h, h'⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha, hST h, hST h'⟩

lemma repCountBetween_symm (S T : Set ℕ) (n : ℕ) :
    repCountBetween S T n = repCountBetween T S n := by
  classical
  unfold repCountBetween
  refine Finset.card_bij (fun a _ => n - a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha ⊢
    refine ⟨⟨by omega, by omega⟩, ha.2.2, ?_⟩
    have : n - (n - a) = a := by omega
    rw [this]
    exact ha.2.1
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ico] at hb
    refine ⟨n - b, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, hb.2.2, ?_⟩
    have : n - (n - b) = b := by omega
    rw [this]
    exact hb.2.1

/-- Every `n ≥ 4 * 2^j₀` falls inside the inner lower-bound interval `[4 * 2^j, 8 * 2^j]`
for `j = Nat.log 2 n - 2 ≥ j₀` (`setup.md` §4). -/
lemma exists_stage_inner_interval {j₀ n : ℕ} (hn : 4 * 2 ^ j₀ ≤ n) :
    ∃ j : ℕ, j₀ ≤ j ∧ 4 * 2 ^ j ≤ n ∧ n ≤ 8 * 2 ^ j := by
  have hpos : 0 < n := by
    have : 0 < 2 ^ j₀ := pow_pos (by norm_num) j₀
    omega
  have hlog_ge : j₀ + 2 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega : n ≠ 0)]
    calc
      2 ^ (j₀ + 2) = 4 * 2 ^ j₀ := by ring
      _ ≤ n := hn
  refine ⟨Nat.log 2 n - 2, by omega, ?_, ?_⟩
  · have hpow : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hsplit : Nat.log 2 n = (Nat.log 2 n - 2) + 2 := by omega
    rw [hsplit] at hpow
    calc
      4 * 2 ^ (Nat.log 2 n - 2) = 2 ^ ((Nat.log 2 n - 2) + 2) := by ring
      _ ≤ n := hpow
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hsplit : Nat.log 2 n + 1 = (Nat.log 2 n - 2) + 3 := by omega
    rw [hsplit] at hlt
    have heq : 2 ^ ((Nat.log 2 n - 2) + 3) = 8 * 2 ^ (Nat.log 2 n - 2) := by ring
    omega

/-- At most 5 stages `j` satisfy `2^j ≤ n ≤ 16 * 2^j` (`setup.md` §4). -/
lemma active_stages_subset {n : ℕ} (hn : 0 < n) :
    ((Finset.range (n + 1)).filter fun j => 2 ^ j ≤ n ∧ n ≤ 16 * 2 ^ j) ⊆
      Finset.Icc (Nat.log 2 n - 4) (Nat.log 2 n) := by
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
  have hle : j ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega : n ≠ 0)).2 hj.2.1
  have hge : Nat.log 2 n ≤ j + 4 := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 ^ (j + 5) ≤ 2 ^ (Nat.log 2 n) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h3 : 2 ^ (j + 5) = 32 * 2 ^ j := by ring
    have h4 : 0 < 2 ^ j := pow_pos (by norm_num) j
    omega
  omega

lemma card_active_stages_le_five {n : ℕ} (hn : 0 < n) :
    ((Finset.range (n + 1)).filter fun j => 2 ^ j ≤ n ∧ n ≤ 16 * 2 ^ j).card ≤ 5 := by
  calc
    ((Finset.range (n + 1)).filter fun j => 2 ^ j ≤ n ∧ n ≤ 16 * 2 ^ j).card
      ≤ (Finset.Icc (Nat.log 2 n - 4) (Nat.log 2 n)).card :=
        Finset.card_le_card (active_stages_subset hn)
    _ = Nat.log 2 n + 1 - (Nat.log 2 n - 4) := Nat.card_Icc _ _
    _ ≤ 5 := by omega

/-- Stage-union reduction (`setup.md` §4): if each stage set `A_j` lies in `[2^j, 8 * 2^j]`,
has stage-local lower bound `L j` on `[4 * 2^j, 8 * 2^j]`, and largest-stage upper bound
`U j` on `[2^j, 16 * 2^j]` against `⋃_{k ≤ j} A_k`, then `A = ⋃_{j ≥ j₀} A_j` satisfies
both two-sided bounds for every `n ≥ 4 * 2^j₀`. -/
theorem stage_union_reduction
    (A_stage : ℕ → Set ℕ) (j₀ : ℕ) (L U : ℕ → ℕ)
    (hsupport : ∀ j, j₀ ≤ j → ∀ a ∈ A_stage j, 2 ^ j ≤ a ∧ a ≤ 8 * 2 ^ j)
    (hlower : ∀ j, j₀ ≤ j → ∀ n, 4 * 2 ^ j ≤ n → n ≤ 8 * 2 ^ j →
      L j ≤ repCount (A_stage j) n)
    (hupper : ∀ j, j₀ ≤ j → ∀ n, 2 ^ j ≤ n → n ≤ 16 * 2 ^ j →
      repCountBetween (A_stage j) (⋃ k ∈ Set.Icc j₀ j, A_stage k) n ≤ U j) :
    let A : Set ℕ := ⋃ j ≥ j₀, A_stage j
    (∀ a ∈ A, 0 < a) ∧
    (∀ n, 4 * 2 ^ j₀ ≤ n →
      (∃ j, j₀ ≤ j ∧ 4 * 2 ^ j ≤ n ∧ n ≤ 8 * 2 ^ j ∧ L j ≤ repCount A n) ∧
      repCount A n ≤
        2 * ∑ j ∈ (Finset.range (n + 1)).filter
          (fun j => j₀ ≤ j ∧ 2 ^ j ≤ n ∧ n ≤ 16 * 2 ^ j), U j) := by
  classical
  intro A
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [A, Set.mem_iUnion, exists_prop] at ha
    obtain ⟨j, hj, haj⟩ := ha
    have h1 := (hsupport j hj a haj).1
    have h2 : 0 < 2 ^ j := pow_pos (by norm_num) j
    omega
  · intro n hn
    constructor
    · obtain ⟨j, hj, hlo, hhi⟩ := exists_stage_inner_interval hn
      refine ⟨j, hj, hlo, hhi, ?_⟩
      refine le_trans (hlower j hj n hlo hhi) ?_
      apply repCount_mono
      intro a ha
      exact Set.mem_iUnion₂.2 ⟨j, hj, ha⟩
    · let active := (Finset.range (n + 1)).filter
        (fun j => j₀ ≤ j ∧ 2 ^ j ≤ n ∧ n ≤ 16 * 2 ^ j)
      let leftSet : ℕ → Finset ℕ := fun j =>
        (Finset.Ico 1 n).filter fun a =>
          a ∈ A_stage j ∧ n - a ∈ ⋃ k ∈ Set.Icc j₀ j, A_stage k
      let rightSet : ℕ → Finset ℕ := fun j =>
        (Finset.Ico 1 n).filter fun a =>
          a ∈ (⋃ k ∈ Set.Icc j₀ j, A_stage k) ∧ n - a ∈ A_stage j
      have hcov : ((Finset.Ico 1 n).filter fun a => a ∈ A ∧ n - a ∈ A) ⊆
          active.biUnion leftSet ∪ active.biUnion rightSet := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha
        obtain ⟨⟨ha1, han⟩, haA, hbA⟩ := ha
        simp only [A, Set.mem_iUnion, exists_prop] at haA hbA
        obtain ⟨ja, hja, haja⟩ := haA
        obtain ⟨jb, hjb, hbjb⟩ := hbA
        have hsup_a := hsupport ja hja a haja
        have hsup_b := hsupport jb hjb (n - a) hbjb
        have hsum_eq : a + (n - a) = n := by omega
        by_cases hle : jb ≤ ja
        · apply Finset.mem_union_left
          rw [Finset.mem_biUnion]
          refine ⟨ja, ?_, ?_⟩
          · simp only [active, Finset.mem_filter, Finset.mem_range]
            have hpow_le : 2 ^ ja ≤ n := by omega
            have hj_lt : ja < n + 1 := by
              have : ja < 2 ^ ja := Nat.lt_two_pow_self
              omega
            have hpow_b : 2 ^ jb ≤ 2 ^ ja := Nat.pow_le_pow_right (by norm_num) hle
            refine ⟨hj_lt, hja, hpow_le, ?_⟩
            omega
          · simp only [leftSet, Finset.mem_filter, Finset.mem_Ico]
            refine ⟨⟨ha1, han⟩, haja, ?_⟩
            exact Set.mem_iUnion₂.2 ⟨jb, ⟨hjb, hle⟩, hbjb⟩
        · have hle' : ja ≤ jb := by omega
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨jb, ?_, ?_⟩
          · simp only [active, Finset.mem_filter, Finset.mem_range]
            have hpow_le : 2 ^ jb ≤ n := by omega
            have hj_lt : jb < n + 1 := by
              have : jb < 2 ^ jb := Nat.lt_two_pow_self
              omega
            have hpow_a : 2 ^ ja ≤ 2 ^ jb := Nat.pow_le_pow_right (by norm_num) hle'
            refine ⟨hj_lt, hjb, hpow_le, ?_⟩
            omega
          · simp only [rightSet, Finset.mem_filter, Finset.mem_Ico]
            refine ⟨⟨ha1, han⟩, ?_, hbjb⟩
            exact Set.mem_iUnion₂.2 ⟨ja, ⟨hja, hle'⟩, haja⟩
      calc
        repCount A n
          ≤ (active.biUnion leftSet ∪ active.biUnion rightSet).card := Finset.card_le_card hcov
        _ ≤ (active.biUnion leftSet).card + (active.biUnion rightSet).card :=
            Finset.card_union_le _ _
        _ ≤ (∑ j ∈ active, (leftSet j).card) + (∑ j ∈ active, (rightSet j).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ (∑ j ∈ active, U j) + (∑ j ∈ active, U j) := by
            refine Nat.add_le_add ?_ ?_
            · refine Finset.sum_le_sum fun j hj => ?_
              simp only [active, Finset.mem_filter] at hj
              exact hupper j hj.2.1 n hj.2.2.1 hj.2.2.2
            · refine Finset.sum_le_sum fun j hj => ?_
              simp only [active, Finset.mem_filter] at hj
              have hsym := repCountBetween_symm (⋃ k ∈ Set.Icc j₀ j, A_stage k) (A_stage j) n
              have hcard : (rightSet j).card = repCountBetween (⋃ k ∈ Set.Icc j₀ j, A_stage k) (A_stage j) n := by
                unfold rightSet repCountBetween; congr 1
              rw [hcard, hsym]
              exact hupper j hj.2.1 n hj.2.2.1 hj.2.2.2
        _ = 2 * ∑ j ∈ active, U j := by omega

end StageUnion

section CarryDetermination

/-- Digit-bin carry determination (`setup.md` §3): if two digit pairs `(a₁, b₁)` and `(a₂, b₂)`
have the same third-bins `⌊3a/p⌋` and `⌊3b/p⌋` and yield the same residue modulo `p` after
adding incoming carry `cin`, then their exact sums and outgoing carries modulo `p` are equal. -/
theorem bin_determines_sum_and_carry {p a₁ b₁ a₂ b₂ cin : ℕ}
    (hp : 0 < p)
    (hba : 3 * a₁ / p = 3 * a₂ / p)
    (hbb : 3 * b₁ / p = 3 * b₂ / p)
    (hmod : (a₁ + b₁ + cin) % p = (a₂ + b₂ + cin) % p) :
    a₁ + b₁ + cin = a₂ + b₂ + cin ∧ (a₁ + b₁ + cin) / p = (a₂ + b₂ + cin) / p := by
  have ha1 : 3 * a₁ = p * (3 * a₁ / p) + (3 * a₁) % p := (Nat.div_add_mod (3 * a₁) p).symm
  have ha2 : 3 * a₂ = p * (3 * a₂ / p) + (3 * a₂) % p := (Nat.div_add_mod (3 * a₂) p).symm
  have hb1 : 3 * b₁ = p * (3 * b₁ / p) + (3 * b₁) % p := (Nat.div_add_mod (3 * b₁) p).symm
  have hb2 : 3 * b₂ = p * (3 * b₂ / p) + (3 * b₂) % p := (Nat.div_add_mod (3 * b₂) p).symm
  have hma1 : (3 * a₁) % p < p := Nat.mod_lt _ hp
  have hma2 : (3 * a₂) % p < p := Nat.mod_lt _ hp
  have hmb1 : (3 * b₁) % p < p := Nat.mod_lt _ hp
  have hmb2 : (3 * b₂) % p < p := Nat.mod_lt _ hp
  have hs1 : a₁ + b₁ + cin = p * ((a₁ + b₁ + cin) / p) + (a₁ + b₁ + cin) % p :=
    (Nat.div_add_mod _ p).symm
  have hs2 : a₂ + b₂ + cin = p * ((a₂ + b₂ + cin) / p) + (a₂ + b₂ + cin) % p :=
    (Nat.div_add_mod _ p).symm
  rw [hba] at ha1
  rw [hbb] at hb1
  have hq : (a₁ + b₁ + cin) / p = (a₂ + b₂ + cin) / p := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : p * ((a₁ + b₁ + cin) / p) + p ≤ p * ((a₂ + b₂ + cin) / p) := by
        nlinarith
      omega
    · have hstep : p * ((a₂ + b₂ + cin) / p) + p ≤ p * ((a₁ + b₁ + cin) / p) := by
        nlinarith
      omega
  exact ⟨by rw [hs1, hs2, hq, hmod], hq⟩

end CarryDetermination

section ParabolaAlgebra

variable {K : Type*} [Field K]

/-- Completing the square for two reciprocal parabolas with nonzero denominators `u, v` and
`u + v ≠ 0` (`fields.md` §1, `endpoint/small-labels.md`). -/
theorem parabola_discriminant {u v lam a b x : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) (hlam : lam ≠ 0) :
    lam * x ^ 2 / u + lam * (a - x) ^ 2 / v = lam * b ↔
      ((u + v) * x / u - a) ^ 2 = (v / u) * ((u + v) * b - a ^ 2) := by
  have he : ((u + v) * x / u - a) ^ 2 - (v / u) * ((u + v) * b - a ^ 2) =
      (u + v) * v / (lam * u) * (lam * x ^ 2 / u + lam * (a - x) ^ 2 / v - lam * b) := by
    field_simp
    ring
  have hfac : (u + v) * v / (lam * u) ≠ 0 :=
    div_ne_zero (mul_ne_zero huv hv) (mul_ne_zero hlam hu)
  rw [← sub_eq_zero (a := ((u + v) * x / u - a) ^ 2), he, mul_eq_zero,
    or_iff_right hfac, sub_eq_zero]

/-- Root-separation symmetric pair parameterization (`endpoint/small-labels.md`
"Separating the two roots"): for any two distinct solutions `(x, y)` and `(x', y')` of
`x + y = a`, `lam x²/u + lam y²/v = b` with `u, v, u + v, lam ≠ 0` and `char K ≠ 2`,
the normalized inputs `x/u, x'/u` and `y/v, y'/v` form two symmetric pairs
`(c + v t, c - v t)` and `(c - u t, c + u t)` with `t ≠ 0`. -/
theorem parabola_root_separation {u v lam a b x y x' y' : K}
    (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (_huv : u + v ≠ 0) (hlam : lam ≠ 0)
    (hxy_sum : x + y = a) (hxy_quad : lam * x ^ 2 / u + lam * y ^ 2 / v = b)
    (hxy'_sum : x' + y' = a) (hxy'_quad : lam * x' ^ 2 / u + lam * y' ^ 2 / v = b)
    (hne : x ≠ x') :
    (x - x' = -(y - y')) ∧
    ((x + x') / u = (y + y') / v) ∧
    ∃ c t : K, t ≠ 0 ∧
      x / u = c + v * t ∧ x' / u = c - v * t ∧
      y / v = c - u * t ∧ y' / v = c + u * t := by
  have hdiff : x - x' = -(y - y') := by
    linear_combination hxy_sum - hxy'_sum
  have hqdiff : lam * (x ^ 2 - x' ^ 2) / u + lam * (y ^ 2 - y' ^ 2) / v = 0 := by
    have : (lam * x ^ 2 / u + lam * y ^ 2 / v) - (lam * x' ^ 2 / u + lam * y' ^ 2 / v) = 0 := by
      rw [hxy_quad, hxy'_quad, sub_self]
    linear_combination this
  have hne_sub : x - x' ≠ 0 := sub_ne_zero.mpr hne
  have hmid : (x + x') / u = (y + y') / v := by
    have hfac : lam * (x - x') * ((x + x') / u - (y + y') / v) =
        lam * (x ^ 2 - x' ^ 2) / u + lam * (y ^ 2 - y' ^ 2) / v := by
      have hy : y - y' = -(x - x') := by linear_combination hdiff
      calc
        lam * (x - x') * ((x + x') / u - (y + y') / v)
          = lam * ((x - x') * (x + x')) / u + lam * ((-(x - x')) * (y + y')) / v := by ring
        _ = lam * ((x - x') * (x + x')) / u + lam * ((y - y') * (y + y')) / v := by rw [hy]
        _ = lam * (x ^ 2 - x' ^ 2) / u + lam * (y ^ 2 - y' ^ 2) / v := by ring
    rw [hqdiff] at hfac
    have hzero : (x + x') / u - (y + y') / v = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hlam hne_sub)
    exact sub_eq_zero.mp hzero
  let c : K := (x + x') / (2 * u)
  let t : K := (x - x') / (2 * u * v)
  have ht : t ≠ 0 := div_ne_zero hne_sub (mul_ne_zero (mul_ne_zero h2 hu) hv)
  refine ⟨hdiff, hmid, c, t, ht, ?_, ?_, ?_, ?_⟩
  · dsimp [c, t]; field_simp; ring
  · dsimp [c, t]; field_simp; ring
  · have hy_mid : (y + y') / (2 * v) = c := by
      dsimp [c]
      calc
        (y + y') / (2 * v) = ((y + y') / v) / 2 := by ring
        _ = ((x + x') / u) / 2 := by rw [hmid]
        _ = (x + x') / (2 * u) := by ring
    have hy_diff : (y - y') / (2 * v) = -(u * t) := by
      dsimp [t]
      have hy : y - y' = -(x - x') := by linear_combination hdiff
      rw [hy]
      field_simp
    calc
      y / v = (y + y') / (2 * v) + (y - y') / (2 * v) := by field_simp; ring
      _ = c + -(u * t) := by rw [hy_mid, hy_diff]
      _ = c - u * t := by ring
  · have hy_mid : (y + y') / (2 * v) = c := by
      dsimp [c]
      calc
        (y + y') / (2 * v) = ((y + y') / v) / 2 := by ring
        _ = ((x + x') / u) / 2 := by rw [hmid]
        _ = (x + x') / (2 * u) := by ring
    have hy_diff : (y - y') / (2 * v) = -(u * t) := by
      dsimp [t]
      have hy : y - y' = -(x - x') := by linear_combination hdiff
      rw [hy]
      field_simp
    calc
      y' / v = (y + y') / (2 * v) - (y - y') / (2 * v) := by field_simp; ring
      _ = c - -(u * t) := by rw [hy_mid, hy_diff]
      _ = c + u * t := by ring

/-- Consequence of `parabola_root_separation`: any coloring `f` of `K` that separates
symmetric pairs `(c - v t, c + v t)` and `(c - u t, c + u t)` for distinct labels `u ≠ v`
forces at most one solution `(x, y)` with prescribed ordered colors `(f (x / u), f (y / v))`. -/
theorem parabola_unique_of_symmetric_coloring {C : Type*} {f : K → C}
    {u v lam a b x y x' y' : K}
    (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) (hlam : lam ≠ 0)
    (hcol : ∀ c t : K, t ≠ 0 → f (c - v * t) ≠ f (c + v * t) ∨ f (c - u * t) ≠ f (c + u * t))
    (hxy_sum : x + y = a) (hxy_quad : lam * x ^ 2 / u + lam * y ^ 2 / v = b)
    (hxy'_sum : x' + y' = a) (hxy'_quad : lam * x' ^ 2 / u + lam * y' ^ 2 / v = b)
    (hfx : f (x / u) = f (x' / u)) (hfy : f (y / v) = f (y' / v)) :
    x = x' ∧ y = y' := by
  by_cases hxx' : x = x'
  · exact ⟨hxx', by linear_combination hxy_sum - hxy'_sum - hxx'⟩
  · exfalso
    obtain ⟨_, _, c, t, ht, hx, hx', hy, hy'⟩ :=
      parabola_root_separation h2 hu hv huv hlam hxy_sum hxy_quad hxy'_sum hxy'_quad hxx'
    rcases hcol c t ht with h1 | h2'
    · exact h1 (by rw [← hx', ← hx, hfx])
    · exact h2' (by rw [← hy, ← hy', hfy])

section FiniteFieldCounting

variable [DecidableEq K] [Fintype K]

/-- Exact finite-field count of solutions `x ∈ K` to `lam x²/u + lam (a - x)²/v = lam b`
(`fields.md` §1, `endpoint/small-labels.md`). -/
theorem parabola_solution_card {u v lam : K}
    (hK : ringChar K ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) (hlam : lam ≠ 0)
    (a b : K) :
    ((Finset.univ.filter fun x : K =>
      lam * x ^ 2 / u + lam * (a - x) ^ 2 / v = lam * b).card : ℤ) =
      1 + quadraticChar K (u * v) * quadraticChar K ((u + v) * b - a ^ 2) := by
  let D : K := (v / u) * ((u + v) * b - a ^ 2)
  let φ : K → K := fun x => (u + v) * x / u - a
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => ?_, fun z => ⟨(z + a) * u / (u + v), ?_⟩⟩
    · exact mul_left_cancel₀ huv ((div_left_inj' hu).mp (sub_left_inj.mp h))
    · dsimp [φ]; field_simp; ring
  have hc : (Finset.univ.filter fun x : K =>
      lam * x ^ 2 / u + lam * (a - x) ^ 2 / v = lam * b).card =
      {x : K | x ^ 2 = D}.toFinset.card := by
    apply Finset.card_bijective φ hφ
    intro x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      Set.mem_ofPred_eq] using parabola_discriminant hu hv huv hlam (a := a) (b := b) (x := x)
  rw [hc, quadraticChar_card_sqrts hK, add_comm]
  have hdiv : quadraticChar K (v / u) = quadraticChar K (u * v) := by
    have hsq := quadraticChar_sq_one hu
    calc
      quadraticChar K (v / u)
        = quadraticChar K u ^ 2 * quadraticChar K (v / u) := by rw [hsq, one_mul]
      _ = quadraticChar K u * (quadraticChar K u * quadraticChar K (v / u)) := by ring
      _ = quadraticChar K u * quadraticChar K (u * (v / u)) := by rw [map_mul]
      _ = quadraticChar K u * quadraticChar K v := by rw [mul_div_cancel₀ _ hu]
      _ = quadraticChar K (u * v) := by rw [← map_mul]
  dsimp [D]
  rw [map_mul, hdiv]

/-- At most 2 solutions for any fixed pair of non-opposite nonzero denominators. -/
theorem parabola_solution_card_le_two {u v lam : K}
    (hK : ringChar K ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) (hlam : lam ≠ 0)
    (a b : K) :
    (Finset.univ.filter fun x : K =>
      lam * x ^ 2 / u + lam * (a - x) ^ 2 / v = lam * b).card ≤ 2 := by
  have he := parabola_solution_card hK hu hv huv hlam a b
  have hmul : quadraticChar K (u * v) * quadraticChar K ((u + v) * b - a ^ 2) =
      quadraticChar K ((u * v) * ((u + v) * b - a ^ 2)) := (map_mul _ _ _).symm
  rw [hmul] at he
  by_cases hz : (u * v) * ((u + v) * b - a ^ 2) = 0
  · rw [hz, quadraticChar_zero] at he
    omega
  · rcases quadraticChar_dichotomy hz with h1 | h2 <;> omega

omit [Fintype K] in
/-- The zero target `(0, 0)` has no nonzero representations when `u + v ≠ 0`. -/
theorem parabola_zero_target_no_nonzero {u v lam x : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) (hlam : lam ≠ 0)
    (hx : lam * x ^ 2 / u + lam * (0 - x) ^ 2 / v = 0) : x = 0 := by
  have hfac : lam * (u + v) / (u * v) * x ^ 2 = 0 := by
    have : lam * x ^ 2 / u + lam * (0 - x) ^ 2 / v = lam * (u + v) / (u * v) * x ^ 2 := by
      field_simp; ring
    rw [← this]
    exact hx
  have hcoeff : lam * (u + v) / (u * v) ≠ 0 :=
    div_ne_zero (mul_ne_zero hlam huv) (mul_ne_zero hu hv)
  by_contra hx0
  exact pow_ne_zero 2 hx0 ((mul_eq_zero.mp hfac).resolve_left hcoeff)

end FiniteFieldCounting

end ParabolaAlgebra

section ExponentialMoment

/-- Elementary bound `exp x - 1 ≤ x * exp M` for `0 ≤ x ≤ M`. -/
lemma exp_sub_one_le_mul_exp {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ x * Real.exp M := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    calc
      (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right h1 hpos.le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  exact le_trans h3 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxM) hx)

/-- Exponential moment decomposition (`endpoint/solution.md` "Bounding the exponential moment"):
splitting a finite index set of key pairs into regular classes (`w i ≤ C₁`) and exceptional
equal-label classes (`i ∈ E`, `w i ≤ Wmax`) controls `∑ (exp (w i) - 1)` in terms of the total
mass `F_tot` and exceptional mass `F_exc`. -/
theorem exp_moment_split {ι : Type*} [DecidableEq ι]
    (S E : Finset ι) (w : ι → ℝ) {C₁ Wmax F_tot F_exc : ℝ}
    (hw_nonneg : ∀ i ∈ S, 0 ≤ w i)
    (hw_reg : ∀ i ∈ S, i ∉ E → w i ≤ C₁)
    (hw_exc : ∀ i ∈ S, i ∈ E → w i ≤ Wmax)
    (hsum_tot : ∑ i ∈ S, w i ≤ F_tot)
    (hsum_exc : ∑ i ∈ S ∩ E, w i ≤ F_exc) :
    ∑ i ∈ S, (Real.exp (w i) - 1) ≤
      F_tot * Real.exp C₁ + F_exc * Real.exp Wmax := by
  have hsplit : ∑ i ∈ S, (Real.exp (w i) - 1) =
      ∑ i ∈ S \ E, (Real.exp (w i) - 1) + ∑ i ∈ S ∩ E, (Real.exp (w i) - 1) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S E), Finset.sdiff_union_inter]
  rw [hsplit]
  have hreg : ∑ i ∈ S \ E, (Real.exp (w i) - 1) ≤ F_tot * Real.exp C₁ := by
    calc
      ∑ i ∈ S \ E, (Real.exp (w i) - 1)
        ≤ ∑ i ∈ S \ E, (w i * Real.exp C₁) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_sdiff] at hi
          exact exp_sub_one_le_mul_exp (hw_nonneg i hi.1) (hw_reg i hi.1 hi.2)
      _ = (∑ i ∈ S \ E, w i) * Real.exp C₁ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i ∈ S, w i) * Real.exp C₁ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos C₁).le
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i hi _ => hw_nonneg i hi)
      _ ≤ F_tot * Real.exp C₁ :=
          mul_le_mul_of_nonneg_right hsum_tot (Real.exp_pos C₁).le
  have hexc : ∑ i ∈ S ∩ E, (Real.exp (w i) - 1) ≤ F_exc * Real.exp Wmax := by
    calc
      ∑ i ∈ S ∩ E, (Real.exp (w i) - 1)
        ≤ ∑ i ∈ S ∩ E, (w i * Real.exp Wmax) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_inter] at hi
          exact exp_sub_one_le_mul_exp (hw_nonneg i hi.1) (hw_exc i hi.1 hi.2)
      _ = (∑ i ∈ S ∩ E, w i) * Real.exp Wmax := (Finset.sum_mul _ _ _).symm
      _ ≤ F_exc * Real.exp Wmax :=
          mul_le_mul_of_nonneg_right hsum_exc (Real.exp_pos Wmax).le
  exact add_le_add hreg hexc

end ExponentialMoment
