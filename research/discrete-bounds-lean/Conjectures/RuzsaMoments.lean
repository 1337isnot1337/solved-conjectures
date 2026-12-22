import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexity, matching sums and the error in truncating a box sum
-/

open scoped BigOperators
open Finset

namespace RuzsaSlowBases

/-! ### 1. Exponential-moment convexity inequalities (`endpoint/README.md`) -/

/-- Convexity step 1 (`endpoint/README.md`): merging at most two ordered classes of weights `u, v`
into an unordered edge of weight `b = u + v` satisfies
`exp (θ (u + v) / 4) - 1 ≤ (1/2) * ((exp (θ u / 2) - 1) + (exp (θ v / 2) - 1))`. -/
theorem exp_convex_merge (θ u v : ℝ) :
    Real.exp (θ * (u + v) / 4) - 1 ≤
      (1 / 2 : ℝ) * ((Real.exp (θ * u / 2) - 1) + (Real.exp (θ * v / 2) - 1)) := by
  have hsq : 0 ≤ (Real.exp (θ * u / 4) - Real.exp (θ * v / 4)) ^ 2 := sq_nonneg _
  have hprod : Real.exp (θ * u / 4) * Real.exp (θ * v / 4) = Real.exp (θ * (u + v) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq1 : Real.exp (θ * u / 4) ^ 2 = Real.exp (θ * u / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq2 : Real.exp (θ * v / 4) ^ 2 = Real.exp (θ * v / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  nlinarith

/-- Convexity step 2 (`endpoint/README.md`): for `0 ≤ t ≤ 1`,
`exp (t * a) - 1 ≤ t * (exp a - 1)`. -/
theorem exp_convex_scale {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : ℝ) :
    Real.exp (t * a) - 1 ≤ t * (Real.exp a - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ a)
    (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  linarith

/-- Applied convexity step 2 on `[0, 2w]`: for `0 ≤ u ≤ 2 * w` and `w > 0`,
`exp (θ * u / 2) - 1 ≤ (u / (2 * w)) * (exp (θ * w) - 1)`. -/
theorem exp_convex_weight_bound {θ u w : ℝ} (hw : 0 < w) (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * w) :
    Real.exp (θ * u / 2) - 1 ≤ (u / (2 * w)) * (Real.exp (θ * w) - 1) := by
  have ht0 : 0 ≤ u / (2 * w) := div_nonneg hu0 (by positivity)
  have ht1 : u / (2 * w) ≤ 1 := (div_le_one (by positivity)).mpr hu2
  have h := exp_convex_scale ht0 ht1 (θ * w)
  have heq : (u / (2 * w)) * (θ * w) = θ * u / 2 := by field_simp
  rwa [heq] at h

/-- Lower-tail heavy-edge truncation (`endpoint/README.md`):
for `θ > 0`, `0 < B ≤ x`, we have
`x ≤ (B / (exp (θ * B) - 1)) * (exp (θ * x) - 1)`. -/
theorem exp_heavy_edge_bound {θ B x : ℝ} (hθ : 0 < θ) (hB : 0 < B) (hBx : B ≤ x) :
    x ≤ (B / (Real.exp (θ * B) - 1)) * (Real.exp (θ * x) - 1) := by
  have hx : 0 < x := lt_of_lt_of_le hB hBx
  have hpos : 0 < Real.exp (θ * B) - 1 := by
    have : 1 < Real.exp (θ * B) := Real.one_lt_exp_iff.mpr (mul_pos hθ hB)
    linarith
  have hscale := exp_convex_scale (t := B / x) (div_nonneg hB.le hx.le)
    ((div_le_one hx).mpr hBx) (θ * x)
  have heq : B / x * (θ * x) = θ * B := by field_simp
  rw [heq] at hscale
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  have hmul := mul_le_mul_of_nonneg_left hscale hx.le
  have heq2 : x * (B / x * (Real.exp (θ * x) - 1)) = B * (Real.exp (θ * x) - 1) := by field_simp
  linarith [hmul, heq2]

/-! ### 2. Matching submatching expansion (`proof.md` §1, `endpoint/README.md`) -/

/-- Exact submatching identity: for any finite set `M` of edges and weights `w`,
`∑ S ∈ M.powerset, ∏ e ∈ S, (exp (θ * w e) - 1) = exp (θ * ∑ e ∈ M, w e)`. -/
theorem matching_submatching_sum {E : Type*} [DecidableEq E] (M : Finset E) (θ : ℝ) (w : E → ℝ) :
    ∑ S ∈ M.powerset, ∏ e ∈ S, (Real.exp (θ * w e) - 1) =
      Real.exp (θ * ∑ e ∈ M, w e) := by
  rw [Finset.mul_sum, Real.exp_sum]
  have hprod : ∏ e ∈ M, Real.exp (θ * w e) =
      ∏ e ∈ M, ((Real.exp (θ * w e) - 1) + 1) := by
    refine Finset.prod_congr rfl fun e _ => by ring
  rw [hprod, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => by simp

/-- Elementary upper bound `∏_{e ∈ E} (1 + a_e) ≤ exp (∑_{e ∈ E} a_e)` for `a_e ≥ 0`. -/
theorem prod_one_add_le_exp_sum {E : Type*} (s : Finset E) {a : E → ℝ} (ha : ∀ e ∈ s, 0 ≤ a e) :
    ∏ e ∈ s, (1 + a e) ≤ Real.exp (∑ e ∈ s, a e) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun e he => by linarith [ha e he]) fun e _ => ?_
  linarith [Real.add_one_le_exp (a e)]

/-! ### 3. Multi-dimensional sparse-grid box truncation sandwich (`endpoint/boxes.md`) -/

/-- Partial sum of `∏_{i < m} u_i(k_i)` over tuples `(k_0, ..., k_{m-1})` with `∑ k_i ≤ L`. -/
def boxLower (u : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, L => ∑ k ∈ Finset.range (L + 1), u m k * boxLower u m (L - k)

/-- Sparse-grid error majorant `∑_{t_0 + ... + t_{m-1} = S} ∏_{i < m} b_i(t_i)`. -/
def boxError (b : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, S => if S = 0 then 1 else 0
  | m + 1, S => ∑ t ∈ Finset.range (S + 1), b m t * boxError b m (S - t)

/-- Product of full decompositions `∏_{i < m} ∑_{k = 0}^{L + 1} u_i(k)`. -/
def boxFull (u : ℕ → ℕ → ℝ) (m L : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, ∑ k ∈ Finset.range (L + 2), u i k

theorem boxLower_nonneg {u : ℕ → ℕ → ℝ} (hu : ∀ i k, 0 ≤ u i k) :
    ∀ m L, 0 ≤ boxLower u m L
  | 0, _ => zero_le_one
  | m + 1, L => Finset.sum_nonneg fun k _ => mul_nonneg (hu m k) (boxLower_nonneg hu m (L - k))

theorem boxLower_mono {u : ℕ → ℕ → ℝ} (hu : ∀ i k, 0 ≤ u i k) :
    ∀ m {L₁ L₂ : ℕ}, L₁ ≤ L₂ → boxLower u m L₁ ≤ boxLower u m L₂
  | 0, _, _, _ => le_rfl
  | m + 1, L₁, L₂, hle => by
    simp only [boxLower]
    calc ∑ k ∈ Finset.range (L₁ + 1), u m k * boxLower u m (L₁ - k)
        ≤ ∑ k ∈ Finset.range (L₁ + 1), u m k * boxLower u m (L₂ - k) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (boxLower_mono hu m (by omega)) (hu m k)
      _ ≤ ∑ k ∈ Finset.range (L₂ + 1), u m k * boxLower u m (L₂ - k) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega))
            (fun k _ _ => mul_nonneg (hu m k) (boxLower_nonneg hu m (L₂ - k)))

/-- Sparse-grid product sandwich (`endpoint/boxes.md`, `check_endpoint.py:box_checks`):
if `u_i(k) ≥ 0` and `∑_{k = t}^{L + 1} u_i(k) ≤ b_i(t)` for every `0 ≤ t ≤ L + 1`, then
`0 ≤ boxFull u m L - boxLower u m L ≤ boxError b m (L + 1)`. -/
theorem box_product_sandwich {u b : ℕ → ℕ → ℝ}
    (hu : ∀ i k, 0 ≤ u i k)
    (hb_nonneg : ∀ i t, 0 ≤ b i t)
    (M : ℕ)
    (htail : ∀ i t, t ≤ M + 1 →
      ∑ k ∈ Finset.Ico t (M + 2), u i k ≤ b i t) :
    ∀ m L, L ≤ M →
      boxLower u m L ≤ ∏ i ∈ Finset.range m, (∑ k ∈ Finset.range (M + 2), u i k) ∧
      (∏ i ∈ Finset.range m, (∑ k ∈ Finset.range (M + 2), u i k)) - boxLower u m L ≤
        boxError b m (L + 1) := by
  intro m
  induction m with
  | zero =>
    intro L _
    simp [boxLower, boxError]
  | succ m ih =>
    intro L hLM
    set F : ℝ := ∏ i ∈ Finset.range m, ∑ k ∈ Finset.range (M + 2), u i k
    have hF_nonneg : 0 ≤ F :=
      Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun k _ => hu i k
    have hsplit : ∑ k ∈ Finset.range (M + 2), u m k =
        (∑ k ∈ Finset.range (L + 1), u m k) + ∑ k ∈ Finset.Ico (L + 1) (M + 2), u m k := by
      have := Finset.sum_range_add_sum_Ico (f := u m) (by omega : L + 1 ≤ M + 2)
      exact this.symm
    have hfull_eq : (∏ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (M + 2), u i k) =
        (∑ k ∈ Finset.range (M + 2), u m k) * F := by
      rw [Finset.prod_range_succ, mul_comm]
    rw [hfull_eq]
    constructor
    · simp only [boxLower]
      calc ∑ k ∈ Finset.range (L + 1), u m k * boxLower u m (L - k)
          ≤ ∑ k ∈ Finset.range (L + 1), u m k * F :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (ih (L - k) (by omega)).1 (hu m k)
        _ = (∑ k ∈ Finset.range (L + 1), u m k) * F := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ k ∈ Finset.range (M + 2), u m k) * F := by
            apply mul_le_mul_of_nonneg_right _ hF_nonneg
            rw [hsplit]
            linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.Ico (L + 1) (M + 2)) => hu m k]
    · -- Split the error into `k ≤ L` (inductive step on `L - k`) plus tail `k ≥ L + 1`.
      have hdiff : (∑ k ∈ Finset.range (M + 2), u m k) * F - boxLower u (m + 1) L =
          (∑ k ∈ Finset.range (L + 1), u m k * (F - boxLower u m (L - k))) +
          (∑ k ∈ Finset.Ico (L + 1) (M + 2), u m k) * F := by
        simp only [boxLower]
        rw [hsplit, add_mul, Finset.sum_mul]
        have : ∑ k ∈ Finset.range (L + 1), u m k * (F - boxLower u m (L - k)) =
            (∑ k ∈ Finset.range (L + 1), u m k * F) -
            (∑ k ∈ Finset.range (L + 1), u m k * boxLower u m (L - k)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      rw [hdiff]
      have hterm1 : ∑ k ∈ Finset.range (L + 1), u m k * (F - boxLower u m (L - k)) ≤
          ∑ k ∈ Finset.range (L + 1), b m k * boxError b m (L + 1 - k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkL : k ≤ L := by
          simp only [Finset.mem_range] at hk; omega
        have huk : u m k ≤ b m k := by
          calc u m k ≤ ∑ j ∈ Finset.Ico k (M + 2), u m j :=
                Finset.single_le_sum (fun j _ => hu m j)
                  (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
            _ ≤ b m k := htail m k (by omega)
        have hih := (ih (L - k) (by omega)).2
        have heq_sub : L - k + 1 = L + 1 - k := by omega
        rw [heq_sub] at hih
        have herr_nonneg : 0 ≤ F - boxLower u m (L - k) :=
          sub_nonneg.mpr (ih (L - k) (by omega)).1
        calc u m k * (F - boxLower u m (L - k))
            ≤ b m k * (F - boxLower u m (L - k)) :=
              mul_le_mul_of_nonneg_right huk herr_nonneg
          _ ≤ b m k * boxError b m (L + 1 - k) :=
              mul_le_mul_of_nonneg_left hih (hb_nonneg m k)
      have hterm2 : (∑ k ∈ Finset.Ico (L + 1) (M + 2), u m k) * F ≤
          b m (L + 1) * boxError b m 0 := by
        have hF_le : F ≤ boxError b m 0 := by
          -- Induction on m: `F ≤ ∏_{i < m} b i 0 = boxError b m 0`
          clear hterm1 hdiff hfull_eq hsplit hF_nonneg ih hLM L
          dsimp only [F]
          induction m with
          | zero => simp [boxError]
          | succ m' ihm' =>
            have h0 : boxError b (m' + 1) 0 = b m' 0 * boxError b m' 0 := by
              simp [boxError]
            rw [h0]
            have hF' : (∏ i ∈ Finset.range (m' + 1), ∑ k ∈ Finset.range (M + 2), u i k) =
                (∑ k ∈ Finset.range (M + 2), u m' k) *
                (∏ i ∈ Finset.range m', ∑ k ∈ Finset.range (M + 2), u i k) := by
              rw [Finset.prod_range_succ, mul_comm]
            rw [hF']
            have hb0 : ∑ k ∈ Finset.range (M + 2), u m' k ≤ b m' 0 := by
              have hIco : Finset.Ico 0 (M + 2) = Finset.range (M + 2) := by
                ext x; simp
              rw [← hIco]
              exact htail m' 0 (Nat.zero_le _)
            exact mul_le_mul hb0 ihm'
              (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun k _ => hu i k)
              (hb_nonneg m' 0)
        exact mul_le_mul (htail m (L + 1) (by omega)) hF_le hF_nonneg (hb_nonneg m (L + 1))
      have hbox_eq : boxError b (m + 1) (L + 1) =
          (∑ k ∈ Finset.range (L + 1), b m k * boxError b m (L + 1 - k)) +
          b m (L + 1) * boxError b m 0 := by
        simp only [boxError, Finset.sum_range_succ, Nat.sub_self]
      linarith

end RuzsaSlowBases
